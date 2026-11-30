# A ruler: the readout's bias by symbol set at saved states (bits; the bias is on 2^-16), and its move between two states.
#   bias_sets.py STATE [STATE...]
import sys
A, D = 257, 224
RB = 3 * (A + 1) * D + 3 * 64 * D + 2 * 64 + 2 * D + 3 * 1088 * D + 2 * 1088 + D * D
sets = {'digits': '0123456789', 'capitals': 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', 'lowercase': 'abcdefghijklmnopqrstuvwxyz', 'brackets': '([{', 'closers': ')]}', 'space,=': ' ='}
prev = None
for path in sys.argv[1:]:
    tokens = open(path, 'rb').read().split(b'\n')[2].split(b' ')
    b = [int(x) / 65536 for x in tokens[RB:RB + A]]
    row = {k: [b[ord(c) - 28] for c in v] for k, v in sets.items()}
    print(path.split('/')[-2] + '/' + path.split('/')[-1] if '/' in path else path)
    for k, v in row.items():
        line = f'  {k:10s} n={len(v):2d} mean={sum(v) / len(v):+6.2f} min={min(v):+6.2f} max={max(v):+6.2f}'
        if prev: line += f'   moved {sum(v) / len(v) - sum(prev[k]) / len(prev[k]):+6.2f}'
        print(line)
    prev = row
