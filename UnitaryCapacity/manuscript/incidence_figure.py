"""Rebuild the vector figure for Appendix H with Python 3.10+ and ReportLab 4.4.9.

Run python incidence_figure.py in manuscript/. The proof is independent of
the rendering. See ../verification/incidence.py for the exact integer tests.
"""
from itertools import combinations, product
from math import cos, pi, sin
from pathlib import Path

import reportlab
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas

HERE = Path(__file__).resolve().parent
FONTS = Path(reportlab.__file__).parent / "fonts"
INK, SLATE, TEAL = "#142F46", "#465E72", "#00675F"
RUST, MIST, WHITE = "#A04518", "#C3D6D9", "#FFFFFF"
DIGITS = (-1, 0, 1)
LABELS = tuple(range(-4, 5))
ADDED = {(-4, -1, 2), (-2, 1, 4)}
SURVIVORS = (-1, 2)


def number(i):
    return str(i).replace("-", "\N{MINUS SIGN}")


def line(i):
    t = i * pi / 9
    return sin(t), cos(t), sin(3 * t)


def crossings():
    """Compute every crossing once. Match all 36 pairs to their exact types."""
    found = {}
    for i, j in combinations(LABELS, 2):
        a, b, c = line(i)
        d, e, f = line(j)
        det = a * e - b * d
        x, y = (c * e - b * f) / det, (a * f - c * d) / det
        hits = tuple(k for k in LABELS
                     for u, v, w in [line(k)] if abs(u*x + v*y - w) < 1e-10)
        exact = tuple(k for k in LABELS if k in (i, j) or (i+j+k) % 9 == 0)
        if hits != exact:
            raise ValueError((hits, exact))
        found[hits] = (x, y)
    return found


def plane():
    """Rows, the two sets of wrap-around diagonals and the columns."""
    def label(a, b):
        return a + 3 * ((b + 1) % 3 - 1)

    families = [[tuple(sorted(label(a, m*a+c) for a in DIGITS)) for c in DIGITS]
                for m in (0, 1, -1)]
    families.append([tuple(label(a, b) for b in DIGITS) for a in DIGITS])
    return families


def check(cross, families):
    triples = {t for group in families for t in group}
    double = {t for t in cross if len(t) == 2}
    real = {t for t in cross if len(t) == 3}
    if len(real) != 10 or len(triples) != 12 or triples != real | ADDED:
        raise ValueError("Incorrect completion")
    if double != {p for t in ADDED for p in combinations(t, 2)}:
        raise ValueError("Incorrect double crossings")
    pairs = [p for t in triples for p in combinations(t, 2)]
    if sorted(pairs) != list(combinations(LABELS, 2)):
        raise ValueError("Pairs do not determine unique lines")
    matches = [(k, t) for k, group in enumerate(families)
               for t in group if set(SURVIVORS) <= set(t)]
    if matches != [(3, (-4, -1, 2))]:
        raise ValueError("Incorrect class or missing mode")
    return matches[0][1]


def text(x, y, s, size=8, color=INK, bold=False, align="center"):
    c.setFillColor(HexColor(color))
    c.setFont("VeraBold" if bold else "Vera", size)
    draw = {"center": c.drawCentredString, "left": c.drawString, "right": c.drawRightString}
    draw[align](x, y, s)


def edge(x, y, u, v, color=SLATE, width=.65, dash=()):
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(width)
    c.setDash(list(dash))
    c.line(x, y, u, v)
    c.setDash()


def dot(x, y, radius, fill, stroke, width=.65):
    c.setLineWidth(width)
    c.setFillColor(HexColor(fill))
    c.setStrokeColor(HexColor(stroke))
    c.circle(x, y, radius, fill=1, stroke=1)


def arrangement(cross):
    """Equal scales in both directions. Clip each line to the viewing box."""
    scale = 21.4
    def xy(x, y):
        return 73 + x*scale, 87 + y*scale

    for i in sorted(LABELS, key=lambda k: k in SURVIVORS):
        s, co, b = line(i)
        ends = []
        for x in (-2.60, 3.04):
            y = (b - s*x) / co
            if abs(y) < 2.64:
                ends.append((x, y))
        if i:
            for y in (-2.64, 2.64):
                x = (b - co*y) / s
                if -2.60 < x < 3.04:
                    ends.append((x, y))
        p, q = ends
        selected = i in SURVIVORS
        color = TEAL if selected else INK
        edge(*xy(*p), *xy(*q), color, 1.38 if selected else .63)
        if abs(i) <= 1:
            x, y = xy(*min(ends))
            text(x-3, y-2.9, number(i), 8, color, selected, "right")
        elif abs(i) == 2:
            x, y = xy(*max(ends))
            text(x+3, y-2.9, number(i), 8, color, selected, "left")
        else:
            x, y = xy(*next(p for p in ends if i*p[1] < 0))
            text(x, y+(3.2 if i < 0 else -9), number(i), 8, color, selected)
    for hits, (x, y) in cross.items():
        if len(hits) == 3:
            dot(*xy(x, y), 2.55, TEAL, WHITE, .57)
        else:
            dot(*xy(x, y), 2.9 if hits == SURVIVORS else 2.12, WHITE, RUST, 1.00)
    dot(14, 7, 2.55, TEAL, WHITE)
    text(20, 4, "10 triple", 8, align="left")
    dot(86, 7, 2.12, WHITE, RUST, 1)
    text(92, 4, "6 double", 8, align="left")


def affine(families):
    """Display the affine plane in a square with opposite sides identified."""
    cx, cy, step = 230, 87, 38
    xy = {a+3*b: (cx+a*step, cy+b*step) for a, b in product(DIGITS, repeat=2)}
    s = 1.5 * step
    c.setStrokeColor(HexColor(MIST))
    c.setLineWidth(.55)
    c.rect(cx-s, cy-s, 2*s, 2*s, stroke=1, fill=0)
    # Across each unit cell, a diagonal wraps whenever a digit crosses a seam.
    for m, group in zip((0, 1, -1), families[:3]):
        for triple in group:
            for i in triple:
                x, y = xy[i]
                r = step/2
                edge(x-r, y-r*m, x+r, y+r*m, SLATE, .57)
    for triple in families[3]:
        x, _ = xy[triple[0]]
        if triple in ADDED:
            edge(x, cy-s, x, cy+s, RUST, 1.6, (3, 3))
        else:
            edge(x, cy-s, x, cy+s, SLATE, .57)
    for i, (x, y) in xy.items():
        selected = i in SURVIVORS
        dot(x, y, 9.2, TEAL if selected else WHITE, TEAL, .9)
        text(x, y-3, number(i), 8.5, WHITE if selected else INK, True)
    edge(179, 7, 197, 7, RUST, 1.6, (3, 3))
    text(203, 4, "Added columns", 8, align="left")


def decode(triple):
    """A single basis input of the coherent relabelling map."""
    x = 330
    y0 = 49
    step = 38
    edge(x, y0, x, y0+2*step, RUST, 1.6, (3, 3))
    for row, i in enumerate(triple):
        y = y0+step*row
        if i in SURVIVORS:
            dot(x, y, 10, TEAL, TEAL)
            text(x, y-3, number(i), 8.5, WHITE, True)
        else:
            c.setDash([2, 2])
            dot(x, y, 11.5, WHITE, RUST, 1.25)
            c.setDash()
            text(x, y-3, number(i), 8.5, RUST, True)
    edge(345, 49, 355, 49, RUST, .85)
    text(360, 46, "Lost mode", 8.5, RUST, True, "left")
    for y in (87, 125):
        edge(343, y, 350, y, TEAL, .85)
    edge(350, 87, 350, 125, TEAL, .85)
    edge(350, 106, 355, 106, TEAL, .85)
    text(360, 103, "Surviving pair", 8.5, TEAL, True, "left")
    for x in (327, 334, 341):
        edge(x, 2, x, 12, INK, .7)
        for y in (2, 7, 12):
            dot(x, y, 1, INK, INK, .3)
    text(350, 4, "Column class", 8, align="left")


def main():
    global c
    cross, families = crossings(), plane()
    triple = check(cross, families)
    for face, fn in (("Vera", "Vera.ttf"), ("VeraBold", "VeraBd.ttf")):
        pdfmetrics.registerFont(TTFont(face, str(FONTS / fn)))
    c = Canvas(str(HERE / "incidence-figure.pdf"), pagesize=(440, 178),
               initialFontName="Vera", initialFontSize=8, pageCompression=1)
    c.setTitle("Figure 1. From nine real lines to recovery after one particle loss")
    c.setSubject("Exact Quantum Capacity of the Qubit Depolarizing Channel at Low Noise")
    c.setAuthor("Lucas Huff")
    c.setCreator("ReportLab")
    c.setLineCap(1)
    for x in (157, 303):
        edge(x, 0.5, x, 176, MIST, .55)
    for x, title in ((77, "(a)  Nine real lines"), (230, "(b)  Affine plane"),
                     (372, "(c)  One particle lost")):
        text(x, 166, title, 8.6, INK, True)
    arrangement(cross)
    affine(families)
    decode(triple)
    c.showPage()
    c.save()


if __name__ == "__main__":
    main()
