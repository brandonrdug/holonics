#!/usr/bin/env python3
"""Bounded private-stream oracle containment; never print or retain numerical components."""
from pathlib import Path
import hashlib
import json
import math
import struct
import sys
import time

HERE = Path(__file__).resolve().parent
WORDS, PARAMETERS, STATES = 32, 96, 160
EXACT_MAGIC = b'HolonicsExactColumnBoundaryV1\n'
CENTRE_MAGIC = b'HolonicsFiniteCenterBoundaryV1\n'
RADIUS_MAGIC = b'HolonicsFiniteRadiusBoundaryV1\n'
LAYOUT = b'[4, 58, 4]|[[4, 4], [58, 4]]|[[4, 4], [4, 4]]|[Some([4, 4]), None, None]|[Some(0), None, None]'
# Existing finite64 exact law gives4534 numerator/4142 denominator bits. Finite preflight
# computes smaller widths independently; this parser's byte guard grants no machine capacity.
NUM_BITS, DEN_BITS = 4534, 4142
INTEGER_BYTES = (max(NUM_BITS, DEN_BITS) + 7) // 8 + 1
OPAQUE_CHUNK_BYTES = 4096  # I/O partition only; never introduces a Word or a comparison.

class Reader:
    def __init__(self, path):
        self.file = Path(path).open('rb')
        self.hash = hashlib.sha256()
        self.size = Path(path).stat().st_size
        self.bytes = 0
    def read(self, n):
        if n < 0 or n > self.size-self.bytes:
            raise ValueError('incomplete bounded private component stream')
        data = self.file.read(n)
        if len(data) != n:
            raise ValueError('incomplete bounded private component stream')
        self.hash.update(data); self.bytes += n
        return data
    def u64(self):
        return struct.unpack('<Q', self.read(8))[0]
    def magic(self, expected):
        if self.read(len(expected)) != expected:
            raise ValueError('private stream scope/version mismatch')
    def layout(self):
        if self.u64() != len(LAYOUT) or self.read(len(LAYOUT)) != LAYOUT:
            raise ValueError('actual full-state layout or discrete phase mismatch')
    def integer(self):
        length = self.u64()
        if not 1 <= length <= INTEGER_BYTES:
            raise ValueError('private integer exceeds derived finite-read byte bound')
        data = self.read(length)
        value = int.from_bytes(data, 'little', signed=True)
        # num-bigint's signed little-endian encoding is minimal, includingzero->[0].
        if len(data) > 1 and ((data[-1] == 0 and data[-2] < 128) or (data[-1] == 255 and data[-2] >= 128)):
            raise ValueError('noncanonical private signed integer')
        return value
    def rat(self):
        n, d = self.integer(), self.integer()
        if d <= 0 or math.gcd(n, d) != 1 or abs(n).bit_length() > NUM_BITS or d.bit_length() > DEN_BITS:
            raise ValueError('noncanonical or out-of-domain private rational')
        return n, d
    def end(self):
        if self.bytes != self.size:
            raise ValueError('unexpected private data beyond declared32 boundaries')
        self.file.close()
    def summary(self):
        return {'sha256': self.hash.hexdigest(), 'bytes': self.bytes}

def equal_rat(a, b):
    return a[0] == b[0] and a[1] == b[1]

def contains(exact, centre, radius):
    n, d = exact; cn, cd = centre; en, ed = radius
    return en >= 0 and abs(n*cd-cn*d)*ed <= en*d*cd

def opaque_equal(a, b):
    size = a.u64()
    if size != b.u64():
        raise ValueError('immutable recording scope/carry representation mismatch')
    while size:
        count = min(size, OPAQUE_CHUNK_BYTES)
        if a.read(count) != b.read(count):
            raise ValueError('immutable recording differs from the matched exact producer')
        size -= count

def run():
    source = json.loads((HERE/'SOURCE.json').read_text())
    reference_path = HERE.parent/source['oracle']['reference_directory']/'EQUALITY.private.bin'
    candidate_path = HERE/'CENTRE.private.bin'
    radius_path = HERE/'RADIUS.private.bin'
    started = time.monotonic_ns()
    reference, centre, radius = Reader(reference_path), Reader(candidate_path), Reader(radius_path)
    reference.magic(EXACT_MAGIC); centre.magic(CENTRE_MAGIC); radius.magic(RADIUS_MAGIC)
    components = 0; physical = 0; canonical = 0; recording_fibre = 0
    for boundary in range(1, WORDS+1):
        if any(reader.u64() != boundary for reader in (reference, centre, radius)):
            raise ValueError('private native boundary schedule mismatch')
        if any(reader.u64() != PARAMETERS for reader in (reference, centre, radius)):
            raise ValueError('private native parameter population mismatch')
        for _ in range(PARAMETERS):
            for reader in (reference, centre, radius): reader.layout()
            for coordinate in range(STATES):
                exact, c, e = reference.rat(), centre.rat(), radius.rat()
                if not contains(exact, c, e):
                    raise ValueError('exact executed oracle lies outside returned centre-plus-radius')
                if coordinate >= 152:  #66 storage +70 arrivals +16 contact states; last8 immutable recording.
                    if exact[0] != 0 or c[0] != 0 or e[0] != 0:
                        raise ValueError('recording material/error fibre is nonzero')
                    recording_fibre += 1
                components += 1
        reference.layout(); centre.layout()
        for _ in range(STATES):
            if not equal_rat(reference.rat(), centre.rat()):
                raise ValueError('actual primal carried motion changed')
            physical += 1
        if reference.u64() != 2*boundary or centre.u64() != 2*boundary:
            raise ValueError('actual canonical tick changed')
        #2 native reference conductances +8 contact momenta +4 recorded resonator momenta.
        for _ in range(14):
            if not equal_rat(reference.rat(), centre.rat()):
                raise ValueError('actual native reference or canonical momentum changed')
            canonical += 1
        opaque_equal(reference, centre)
    for reader in (reference, centre, radius): reader.end()
    if reference.hash.hexdigest() != source['oracle']['exact_stream_sha256']:
        raise ValueError('matched exact reference digest changed')
    result = {
        'status': 'PASS', 'boundaries': WORDS, 'pressure_ticks':64,
        'contained_material_components': components,
        'equal_actual_primal_components': physical,
        'equal_native_reference_and_canonical_components':canonical,
        'zero_recording_J_and_E_components':recording_fibre,
        'equal_immutable_recording_boundaries':WORDS,
        'reference':reference.summary(), 'centre':centre.summary(), 'radius':radius.summary(),
        'wall_ns':time.monotonic_ns()-started,
        'memory_scope':'three rational component pairs at a time;4096-byte opaque recording chunks; no oracle vectors retained',
        'claim':'exact executed oracle containment and unchanged physical/canonical/recording carries, not exactJ equality or learning acceptance',
    }
    return result

if __name__ == '__main__':
    target = HERE/'VERIFY.RESULT.json'
    if target.exists():
        raise SystemExit('error preserve previous independent verification receipt')
    started = time.monotonic_ns()
    try:
        result = run()
    except Exception as error:
        result = {'status':'FAIL','reason':str(error),'wall_ns':time.monotonic_ns()-started,
                  'scope':'no raw input or private component emitted'}
    target.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,sort_keys=True),flush=True)
    raise SystemExit(0 if result['status']=='PASS' else 1)
