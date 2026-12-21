"""Add missing Unicode maps to Computer Modern subsets in the typeset PDF.

With Python 3.10+ and pypdf 6.10.0, pass the input PDF and a separate output
filename. Existing mappings and the page drawing streams are preserved.
The TeX source is authoritative for the structure of displayed mathematics.
"""
from pathlib import Path
import sys
from pypdf import PdfReader, PdfWriter
from pypdf.generic import DecodedStreamObject, NameObject

# Decimal slot numbers in the Computer Modern Symbol (OMS) encoding.
SYMBOL = {0:"−", 1:"·", 2:"×", 6:"±", 10:"⊗", 20:"≤", 21:"≥", 22:"≼", 23:"≽", 25:"≈", 94:"∧",
          33:"→", 40:"⇐", 41:"⇒", 49:"∞", 50:"∈",
          65:"𝒜", 66:"ℬ", 67:"𝒞", 69:"ℰ", 70:"ℱ", 81:"𝒬", 82:"ℛ", 83:"𝒮",
          85:"𝒰", 86:"𝒱", 91:"∪", 102:"{", 103:"}", 104:"⟨", 105:"⟩", 106:"|", 107:"‖", 110:"∖", 112:"√"}


SYMBOL.update({
    8:"⊕", 14:"∘", 18:"⊆", 31:"≻", 35:"↓", 60:"ℜ",
    68:"𝒟", 72:"ℋ", 74:"𝒥", 76:"ℒ", 80:"𝒫",
    98:"⌊", 99:"⌋", 100:"⌈", 101:"⌉",
})

SYMBOL.update({7:"∓", 63:"⊥", 71:"𝒢", 75:"𝒦", 78:"𝒩", 79:"𝒪"})

# OT1 Roman text, including ligatures and combining diacritics.
ROMAN = {i:chr(i) for i in range(32,123)}
ROMAN.update(enumerate("ΓΔΘΛΞΠΣΥΦΨΩ"))
ROMAN.update({
    11:"ff", 12:"fi", 13:"fl", 14:"ffi", 15:"ffl", 16:"ı", 17:"ȷ",
    18:"\u0300", 19:"\u0301", 20:"\u030c", 21:"\u0306", 22:"\u0304",
    23:"\u030a", 24:"\u0327", 25:"ß", 26:"æ", 27:"œ", 28:"ø", 29:"Æ",
    30:"Œ", 31:"Ø", 34:"”", 39:"’", 60:"¡", 62:"¿", 92:"“", 94:"\u0302",
    95:"\u0307", 96:"‘", 123:"–", 124:"—", 125:"\u030b", 126:"\u0303",
    127:"\u0308",
})

# OMX operators and delimiters. The very tall parentheses and brackets
# use separate top, middle and bottom glyphs.
EXTENSION = {
    0:"(", 1:")", 2:"[", 3:"]", 12:"⏐", 13:"‖", 16:"(", 17:")",
    18:"(", 19:")", 22:"⌊", 23:"⌋", 26:"{", 27:"}", 32:"(", 33:")",
    34:"[", 35:"]", 40:"{", 41:"}", 48:"⎛", 49:"⎞", 50:"⎡", 51:"⎤",
    52:"⎣", 53:"⎦", 64:"⎝", 65:"⎠", 66:"⎜", 67:"⎟", 78:"⊗", 79:"⊗",
    80:"∑", 81:"∏", 88:"∑", 89:"∏", 104:"[", 105:"]", 112:"√", 113:"√",
}
# Additional slots used by the oscillator proof in v1.1.0.
# The zero-width slash and mapsto stem precede their base symbols.
# Use a prefix negation and a vertical stroke in linearized text.
SYMBOL.update({54:"¬", 55:"|", 73:"ℐ"})
EXTENSION.update({77:"⊕", 82:"∫", 90:"∫", 114:"√"})
MAPS = {"CMSY10":SYMBOL, "CMR10":ROMAN, "CMR9":ROMAN, "CMEX10":EXTENSION}


def cmap(font_name, slots):
    lines = ["/CIDInit /ProcSet findresource begin", "12 dict begin", "begincmap",
             "/CIDSystemInfo << /Registry (Adobe) /Ordering (UCS) /Supplement 0 >> def",
             f"/CMapName /{font_name}-UCS def", "/CMapType 2 def",
             "1 begincodespacerange", "<00> <FF>", "endcodespacerange",
             f"{len(slots)} beginbfchar"]
    for n in slots:
        code = MAPS[font_name][n].encode("utf-16-be").hex().upper()
        lines.append(f"<{n:02X}> <{code}>")
    lines += ["endbfchar", "endcmap", "CMapName currentdict /CMap defineresource pop",
              "end", "end", ""]
    return "\n".join(lines).encode("ascii")


def convert(path, result):
    if path.resolve() == result.resolve():
        raise ValueError("Choose a separate output filename")
    reader = PdfReader(path)
    writer = PdfWriter(clone_from=reader)
    n = 0
    for page in writer.pages:
        for ref in page["/Resources"]["/Font"].values():
            f = ref.get_object()
            font_name = f["/BaseFont"].split("+")[-1]
            if font_name not in MAPS or "/ToUnicode" in f:
                continue
            if f["/Subtype"] != "/Type1" or "/Encoding" in f:
                raise ValueError("Unexpected Computer Modern encoding")
            slots = [i+f["/FirstChar"] for i,w in enumerate(f["/Widths"]) if w]
            if font_name == "CMSY10":
                charset = f["/FontDescriptor"].get("/CharSet", "").split("/")
                extras = [j for j, name in ((54, "negationslash"), (55, "mapsto"))
                          if name in charset]
                slots = sorted(set(slots).union(extras))
            if not set(slots).issubset(MAPS[font_name]):
                raise ValueError("Review the mapping for new symbols")
            stream = DecodedStreamObject()
            stream.set_data(cmap(font_name, slots))
            f[NameObject("/ToUnicode")] = writer._add_object(stream)
            n += 1
    writer.write(result)
    output = PdfReader(result, strict=True)
    if len(output.pages) != len(reader.pages) or not all(
        a.get_contents().get_data()==b.get_contents().get_data()
        for a,b in zip(reader.pages,output.pages,strict=True)):
        raise ValueError("Page contents changed unexpectedly")
    print(n,"font mappings supplied. Page streams unchanged.")


if __name__ == "__main__":
    if len(sys.argv)!=3:
        sys.exit("Usage: python symbols.py input.pdf searchable.pdf")
    convert(Path(sys.argv[1]),Path(sys.argv[2]))

