import subprocess,time
commands=[['cargo', 'check', '--workspace', '--all-targets'], ['cargo', 'test', '-p', 'holonics', '--lib', 'ratio::linear::vector::', '--', '--nocapture', '--test-threads=4'], ['cargo', 'test', '-p', 'holonics', '--lib', 'hnn::word::variation', '--', '--nocapture', '--test-threads=4'], ['cargo', 'test', '-p', 'holonics', '--lib', 'recorded', '--', '--nocapture', '--test-threads=4'], ['cargo', 'test', '-p', 'holonics', '--test', 'recorded_input', '--', '--nocapture', '--test-threads=4'], ['bash', 'tools/gate.sh']]
for c in commands:
 s=time.monotonic_ns();print("stage start "+" ".join(c),flush=True);r=subprocess.call(c);print("stage exit "+str(r)+" wall_ns "+str(time.monotonic_ns()-s),flush=True)
 if r:raise SystemExit(r)
