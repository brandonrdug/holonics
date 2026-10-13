import subprocess,time
commands=[['cargo', 'test', '-p', 'holonics', '--lib', 'hnn::word::variation::integral::tests', '--', '--nocapture', '--test-threads=4']]
for c in commands:
 s=time.monotonic_ns(); print("stage start "+" ".join(c),flush=True);r=subprocess.call(c); print("stage exit "+str(r)+" wall_ns "+str(time.monotonic_ns()-s),flush=True)
 if r: raise SystemExit(r)
