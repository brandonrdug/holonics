# A ruler's state from a word state, no deposit: the word's own lines dropped (its `word` line, its ring rows, its `key` line) and
# every line that holds one number an entry of the material cut back to the material without the rings' entries, so a binary that
# does not know the word's form reads the tables as free rows. A forward's reading alone; held to the unstripped state's codes
# where a binary reads both (DP at 400 sections: equal to the last digit).
#   strip_word.py IN OUT
import sys
lines = open(sys.argv[1], 'rb').read().split(b'\n')
w = next(i for i, l in enumerate(lines) if l.startswith(b'word '))
rings = len(lines[w + 1].split(b' '))
drop = {w, w + 1}
if lines[w + 2].startswith(b'key '): drop.add(w + 2)
cut = 0
for i, l in enumerate(lines):
    if i <= w or i in drop: continue
    t = l.split(b' ')
    if len(t) > 2 * rings and len(t) > 1000000:   # one number an entry of the material, behind a name or bare
        lines[i] = b' '.join(t[:len(t) - rings]); cut += 1
for i, l in enumerate(lines):
    if l.startswith(b'lattice ') and i not in drop:   # one spread a family: the word's families are the last
        lines[i] = b' '.join(l.split(b' ')[:84])   # 84: the count a state without a word holds
out = b'\n'.join(l for i, l in enumerate(lines) if i not in drop)
open(sys.argv[2], 'wb').write(out)
print(f'STRIPPED word_line={w} ring_entries={rings} lines_cut={cut} lines={len(lines) - len(drop)} bytes={len(out)}')
