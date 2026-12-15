"""In-memory negative controls for check_stream.py. No certificate writes."""
from pathlib import Path
import sys
import json
sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_stream import BASE, parse_record, verify

def reject(label, why, run):
    try:
        run()
    except ValueError as exc:
        if not exc.args or type(exc.args[0]) is not tuple or exc.args[0][0] != why:
            raise
        print("Rejected", label, "by", why)
        return
    raise AssertionError("Undetected change to "+label)

def encode(row):
    return json.dumps(row,separators=(",",":")).encode("ascii")

def main():
    rows = (BASE/"matrices.jsonl").read_bytes().splitlines()
    record = next(r for r in rows if r.startswith(b'["terminal-zero"'))
    terminal = json.loads(record)
    key = tuple(terminal[1])
    def zero():
        parse_record(encode(terminal),"terminal-zero",key,4)
    zero()
    terminal[3][0][0][0] = 0.0
    reject("floating-point zero", "integer pair", zero)
    terminal[3][0][0][0] = False
    reject("Boolean entry", "integer pair", zero)
    terminal[3][0][0][0] = 1
    reject("nonzero endpoint", "terminal", zero)
    terminal = json.loads(record)
    terminal[4][1] = 0.0
    reject("floating-point minor", "integer minors", zero)
    terminal = json.loads(record)
    terminal[1][0] = float(key[0])
    reject("floating-point index", "index", zero)
    terminal = json.loads(record)
    terminal[2] = "-1"
    reject("negative scale", "scale text", zero)

    first = next(i for i,r in enumerate(rows) if r.startswith(b'["Bernstein"'))
    def test(stream):
        verify(b"\n".join(stream)+b"\n")
    reject("omitted leaf", "index", lambda:test(rows[:first]+rows[first+9:]))
    reject("duplicated coefficient", "index", lambda:test(rows[:first+1]+rows[first:]))
    item = json.loads(rows[first])
    kind, coords, factor, matrix, minors = item
    item[3] = [[[2*x,2*y] for x,y in row] for row in matrix]
    item[4] = [m*2**j for j,m in enumerate(minors,1)]
    # Doubling the matrix and correcting all minors preserves strict
    # positivity. It must still fail the independent polynomial calculation.
    parse_record(encode(item),kind,tuple(coords),4)
    reject("positive but incorrect coefficient", "polynomial mismatch",
           lambda:test(rows[:first]+[encode(item)]+rows[first+1:]))
    print("All nine stream mutation tests passed.")

if __name__=="__main__":
    main()
