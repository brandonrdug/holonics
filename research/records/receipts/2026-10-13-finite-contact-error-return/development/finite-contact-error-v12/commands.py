import subprocess,time
commands=[['cargo', 'test', '-p', 'holonics', '--lib', 'a_lattice_recorded_resident_lands_total_contact_return_and_continues_the_same_port', '--', '--nocapture', '--test-threads=4'], ['cargo', 'test', '-p', 'holonics', '--lib', 'hnn::word::variation::integral::tests', '--', '--nocapture', '--test-threads=4']]
result=0
for c in commands:
 s=time.monotonic_ns(); print("stage start "+" ".join(c),flush=True);r=subprocess.call(c); print("stage exit "+str(r)+" wall_ns "+str(time.monotonic_ns()-s),flush=True);result=max(result,r)
raise SystemExit(result)
