import sys, re
# standing contacts reading both units 2 and 3 behind (mask bits 3-5 and 6-8), from a state's PARTS
for d in sys.argv[1:]:
    n = 0; tot = 0
    for line in open(d + '/PARTS', errors='replace'):
        if 'object=contact' not in line or not line.startswith('part'):
            continue
        f = dict(kv.split('=', 1) for kv in line.rstrip('\n').split('\t')[1:] if '=' in kv)
        if f.get('standing') != '1':
            continue
        tot += 1
        m = int(f['mask'], 16)
        if m & 0o70 and m & 0o700:
            n += 1
    print(d, 'standing', tot, 'long', n)
