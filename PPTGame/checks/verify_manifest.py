"""Validate all SHA-256 entries of an unpacked, unchanged release tree.

Extra local files, e.g. build artifacts, are tolerated unless --strict.
There is intentionally no self-digest of SHA256SUMS. Check the separate ZIP
digest before extraction if comparing an archive.
"""
from pathlib import Path, PurePosixPath
from hashlib import sha256
import argparse
import re


PAPER = "paper/Quantum Pseudo-Telepathy with Bound Entanglement.pdf"


def validate(root, strict):
    index = root/"SHA256SUMS"
    expected = set()
    for i,l in enumerate(index.read_text(encoding="utf-8").splitlines(),1):
        m = re.fullmatch(r"([0-9a-f]{64})  ([A-Za-z0-9./_-]+|" + re.escape(PAPER) + r")", l)
        if not m:
            raise ValueError(f"malformed line {i}")
        name = m[2]
        rel = PurePosixPath(name)
        if (name in expected or name=="SHA256SUMS" or rel.is_absolute()
                or rel.as_posix()!=name or ".." in rel.parts):
            raise ValueError("invalid or duplicate path "+name)
        p = root/name
        if not p.resolve().is_relative_to(root.resolve()) or p.is_symlink() or not p.is_file():
            raise ValueError("file missing, external or linked: "+name)
        if sha256(p.read_bytes()).hexdigest()!=m[1]:
            raise ValueError("digest mismatch: "+name)
        expected.add(name)
    if not {"lean/BoundGame.lean","lean/PPTGame.lean","lean/Audit.lean",
            "lean/lake-manifest.json",PAPER,"paper/paper.tex"} <= expected:
        raise ValueError("incomplete manifest")
    if strict:
        actual={f.relative_to(root).as_posix() for f in root.rglob("*") if f.is_file()}
        diff=actual^(expected|{"SHA256SUMS"})
        if diff:
            raise ValueError("tree differs from manifest: "+repr(sorted(diff)[:5]))
    print(len(expected),"files agree with SHA256SUMS.")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--strict", action="store_true",help="also reject extra files")
    validate(Path(__file__).resolve().parents[1],cli.parse_args().strict)

