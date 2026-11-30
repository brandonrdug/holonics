# A ruler's state from a saved one, no deposit: one class-indexed store's rows rotated by one step within a set of symbols
# (class c takes the row of the next symbol of its set).   plant_store.py STORE SETS IN OUT
#   STORE: enc | before | after | moment_before | moment_after | pace | bias | tables (enc, before, after) | moments (both) | all
#   SETS:  capitals | digits | both | free17 (the lowercase letters outside the moves' own words copy, reverse and close)
import sys, hashlib
store, sets, src, dst = sys.argv[1:5]
A, D, TM2 = 257, 224, 32
RB = 3 * (A + 1) * D + 3 * 64 * D + 2 * 64 + 2 * D + 3 * 1088 * D + 2 * 1088 + D * D
assert RB == 1000448
MB = RB + A; MA = MB + (A + 1) * TM2; PACE = MA + (A + 1) * TM2 + 8 + 64 * D + 64
blocks = {'enc': [(0, D)], 'before': [((A + 1) * D, D)], 'after': [(2 * (A + 1) * D, D)], 'moment_before': [(MB, TM2)], 'moment_after': [(MA, TM2)],
          'pace': [(PACE, 1), (PACE + A + 1, 1)], 'bias': [(RB, 1)]}
blocks['tables'] = blocks['enc'] + blocks['before'] + blocks['after']
blocks['moments'] = blocks['moment_before'] + blocks['moment_after']
blocks['all'] = blocks['tables'] + blocks['moments'] + blocks['pace'] + blocks['bias']
cls = lambda ch: ord(ch) - 28
groups = {'capitals': [[cls(c) for c in 'ABCDEFGHIJKLMNOPQRSTUVWXYZ']], 'digits': [[cls(c) for c in '0123456789']]}
groups['both'] = groups['capitals'] + groups['digits']
groups['free17'] = [[cls(c) for c in 'abdfghijkmnqtuwxz']]
lines = open(src, 'rb').read().split(b'\n')
tokens = lines[2].split(b' ')
moved = 0
for base, w in blocks[store]:
    for group in groups[sets]:
        old = [tokens[base + c * w: base + (c + 1) * w] for c in group]
        for k, c in enumerate(group):
            new = old[(k + 1) % len(group)]
            moved += sum(x != y for x, y in zip(old[k], new)); tokens[base + c * w: base + (c + 1) * w] = new
lines[2] = b' '.join(tokens)
out = b'\n'.join(lines)
open(dst, 'wb').write(out)
print(f'PLANTED store={store} sets={sets} entries_moved={moved} bytes={len(out)} sha256={hashlib.sha256(out).hexdigest()}')
