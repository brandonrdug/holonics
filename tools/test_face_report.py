"""Independent arithmetic and causal controls for the return reader."""
import unittest
from collections import Counter
from fractions import Fraction

from face_report import W, combine, evaluate, product
from face_writes import displayed


class Faces(unittest.TestCase):
    def test_endpoints(self):
        for m,n in [(0,7),(5,0),(3,7),(W**17+5,W**19-7)]:
            L=U=total=0
            for x,y in [(0,0),(1,1),(3,W-18),(W-9,12),(5,5)]:
                cells=combine(m,n,(L,x),(U,y))
                before=Fraction(m*L+n*U,m+n)
                L+=x
                U+=y
                after=Fraction(m*L+n*U,m+n)
                self.assertEqual(cells,int(after)-int(before))
                total+=cells
            self.assertEqual((total,L,U),(W,W,W))

    def test_observe_after_prediction(self):
        # The same first observation must change the second prediction,
        # even though the two local intervals are exactly as before.
        def offer(age,width):
            return (1,0,width,1,age,W//2,1,0,9,0,9,width,width,0,0,9)
        for first, expected in [(1,8),(9,5)]:
            rows=evaluate([offer(1,first),offer(2,1)],[(1,first),(1,1)],Counter())
            self.assertEqual(rows[0][4],rows[0][5])
            self.assertEqual(rows[1][4],5)
            self.assertEqual(rows[1][5],expected)
            self.assertEqual(rows[1][9],expected)

    def test_support_and_price(self):
        t=(1,0,1,1,1,1,1,0,0,0,1,1,1,0,0,1)
        with self.assertRaisesRegex(ValueError,"support"):
            evaluate([t],[(1,1)],Counter())
        with self.assertRaisesRegex(ValueError,"original"):
            evaluate([t],[(1,2)],Counter())
        self.assertEqual(product([5]*130),5**130)

    def test_display_is_lossy(self):
        self.assertEqual(displayed(b"\x00\x01\n"),displayed(b"\x02\x03\\n"))


if __name__=="__main__":
    unittest.main()
