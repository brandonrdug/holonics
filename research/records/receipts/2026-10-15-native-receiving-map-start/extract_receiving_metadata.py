"""Read only retained map metadata; emit no source, matrix or carry values.

The law serializer places `receiving rows columns` immediately after
`pair-scale`, followed by rows and the map-codec descriptor. Other receiving
statistics in the same outer continuation are deliberately not matrices.
"""
from pathlib import Path
from fractions import Fraction
import hashlib
import json

root = Path(__file__).resolve().parent.parent
inputs = {
    'horizon8193-v28': '7a061dd155e279bc04284a6af31af339186c2da1a5315ee458d6540e2122695e',
    'next8194-v33': 'f40acefd4a326b2fe8f2593a4e5d3e56e1d82461918d0adcc9290379cdee9b27',
}
out = []
for run, expected in inputs.items():
    file = root / run / 'BOUNDARY.public.current'
    payload = file.read_bytes()
    digest = hashlib.sha256(payload).hexdigest()
    assert digest == expected
    lines = payload.decode().splitlines()
    maps = []
    for i, line in enumerate(lines):
        if not (line.startswith('receiving ') and len(line.split()) == 3
                and i > 0 and lines[i - 1].startswith('pair-scale ')):
            continue
        _, rows, columns = line.split()
        rows, columns = int(rows), int(columns)
        assert rows > 0 and columns > 0
        raw = [row.split() for row in lines[i + 1:i + 1 + rows]]
        assert len(raw) == rows and all(len(row) == columns for row in raw)
        values = [Fraction(x) for row in raw for x in row]
        codec = lines[i + 1 + rows].split()
        assert codec[0] == 'map-codec'
        record = {
            'shape': [rows, columns],
            'nonzero': sum(x != 0 for x in values),
            'max_numerator_bits': max(abs(x.numerator).bit_length() for x in values),
            'max_denominator_bits': max(x.denominator.bit_length() for x in values),
            'codec_present': codec[1] != 'none',
        }
        if record['codec_present']:
            assert len(codec) == 6
            grain, rr, cc, level = map(int, codec[1:5])
            unit = Fraction(codec[5])
            assert (rr, cc) == (rows, columns) and unit > 0
            assert unit == Fraction(1, 1 << level)
            at = i + 1 + rows
            while not lines[at].startswith('map-carry '):
                at += 1
            count = int(lines[at].split()[1])
            entries = [lines[at + k + 1].split() for k in range(count)]
            assert all(len(e) == 2 for e in entries)
            indexes = [int(e[0]) for e in entries]
            assert len(set(indexes)) == count
            assert all(0 <= j < rows * columns for j in indexes)
            carries = [Fraction(e[1]) for e in entries]
            record.update(
                grain=grain, level=level,
                unit_numerator_bits=unit.numerator.bit_length(),
                unit_denominator_bits=unit.denominator.bit_length(),
                carry_entries=count,
                carry_nonzero=sum(x != 0 for x in carries),
                all_signed_carries_in_own_half_open_cell=all(
                    -unit / 2 <= x < unit / 2 for x in carries),
            )
        maps.append(record)
    assert len(maps) == 1 and maps[0]['shape'] == [4, 4]
    out.append({'boundary': run, 'point_sha256': digest, 'receiving': maps})

print(json.dumps(out, indent=2))
