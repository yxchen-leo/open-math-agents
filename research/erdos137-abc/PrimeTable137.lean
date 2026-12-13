import PrimeBase137

/-!
# Prime counts at the finitely many endpoints used by Hundred137

All numerals below are checked by pc_advance and kernel computation.
Intermediate steps cap the number of new integers in each segment.
-/

namespace E137Proof.FiniteTest

set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

lemma pc235 : Nat.primeCounting 235 = 51 :=
  pc_advance 128 107 31 51 pc128 (by decide) (by decide) (by decide +kernel)

lemma pc248 : Nat.primeCounting 248 = 53 :=
  pc_advance 235 13 51 53 pc235 (by decide) (by decide) (by decide +kernel)

lemma pc249 : Nat.primeCounting 249 = 53 :=
  pc_advance 248 1 53 53 pc248 (by decide) (by decide) (by decide +kernel)

lemma pc251 : Nat.primeCounting 251 = 54 :=
  pc_advance 249 2 53 54 pc249 (by decide) (by decide) (by decide +kernel)

lemma pc313 : Nat.primeCounting 313 = 65 :=
  pc_advance 251 62 54 65 pc251 (by decide) (by decide) (by decide +kernel)

lemma pc316 : Nat.primeCounting 316 = 65 :=
  pc_advance 313 3 65 65 pc313 (by decide) (by decide) (by decide +kernel)

lemma pc319 : Nat.primeCounting 319 = 66 :=
  pc_advance 316 3 65 66 pc316 (by decide) (by decide) (by decide +kernel)

lemma pc324 : Nat.primeCounting 324 = 66 :=
  pc_advance 319 5 66 66 pc319 (by decide) (by decide) (by decide +kernel)

lemma pc330 : Nat.primeCounting 330 = 66 :=
  pc_advance 324 6 66 66 pc324 (by decide) (by decide) (by decide +kernel)

lemma pc332 : Nat.primeCounting 332 = 67 :=
  pc_advance 330 2 66 67 pc330 (by decide) (by decide) (by decide +kernel)

lemma pc336 : Nat.primeCounting 336 = 67 :=
  pc_advance 332 4 67 67 pc332 (by decide) (by decide) (by decide +kernel)

lemma pc346 : Nat.primeCounting 346 = 68 :=
  pc_advance 336 10 67 68 pc336 (by decide) (by decide) (by decide +kernel)

lemma pc360 : Nat.primeCounting 360 = 72 :=
  pc_advance 346 14 68 72 pc346 (by decide) (by decide) (by decide +kernel)

lemma pc375 : Nat.primeCounting 375 = 74 :=
  pc_advance 360 15 72 74 pc360 (by decide) (by decide) (by decide +kernel)

lemma pc395 : Nat.primeCounting 395 = 77 :=
  pc_advance 375 20 74 77 pc375 (by decide) (by decide) (by decide +kernel)

lemma pc408 : Nat.primeCounting 408 = 79 :=
  pc_advance 395 13 77 79 pc395 (by decide) (by decide) (by decide +kernel)

lemma pc420 : Nat.primeCounting 420 = 81 :=
  pc_advance 408 12 79 81 pc408 (by decide) (by decide) (by decide +kernel)

lemma pc432 : Nat.primeCounting 432 = 83 :=
  pc_advance 420 12 81 83 pc420 (by decide) (by decide) (by decide +kernel)

lemma pc448 : Nat.primeCounting 448 = 86 :=
  pc_advance 432 16 83 86 pc432 (by decide) (by decide) (by decide +kernel)

lemma pc460 : Nat.primeCounting 460 = 88 :=
  pc_advance 448 12 86 88 pc448 (by decide) (by decide) (by decide +kernel)

lemma pc470 : Nat.primeCounting 470 = 91 :=
  pc_advance 460 10 88 91 pc460 (by decide) (by decide) (by decide +kernel)

lemma pc472 : Nat.primeCounting 472 = 91 :=
  pc_advance 470 2 91 91 pc470 (by decide) (by decide) (by decide +kernel)

lemma pc475 : Nat.primeCounting 475 = 91 :=
  pc_advance 472 3 91 91 pc472 (by decide) (by decide) (by decide +kernel)

lemma pc478 : Nat.primeCounting 478 = 91 :=
  pc_advance 475 3 91 91 pc475 (by decide) (by decide) (by decide +kernel)

lemma pc479 : Nat.primeCounting 479 = 92 :=
  pc_advance 478 1 91 92 pc478 (by decide) (by decide) (by decide +kernel)

lemma pc486 : Nat.primeCounting 486 = 92 :=
  pc_advance 479 7 92 92 pc479 (by decide) (by decide) (by decide +kernel)

lemma pc496 : Nat.primeCounting 496 = 94 :=
  pc_advance 486 10 92 94 pc486 (by decide) (by decide) (by decide +kernel)

lemma pc498 : Nat.primeCounting 498 = 94 :=
  pc_advance 496 2 94 94 pc496 (by decide) (by decide) (by decide +kernel)

lemma pc505 : Nat.primeCounting 505 = 96 :=
  pc_advance 503 2 96 96 pc503 (by decide) (by decide) (by decide +kernel)

lemma pc520 : Nat.primeCounting 520 = 97 :=
  pc_advance 505 15 96 97 pc505 (by decide) (by decide) (by decide +kernel)

lemma pc540 : Nat.primeCounting 540 = 99 :=
  pc_advance 520 20 97 99 pc520 (by decide) (by decide) (by decide +kernel)

lemma pc562 : Nat.primeCounting 562 = 102 :=
  pc_advance 540 22 99 102 pc540 (by decide) (by decide) (by decide +kernel)

lemma pc592 : Nat.primeCounting 592 = 107 :=
  pc_advance 562 30 102 107 pc562 (by decide) (by decide) (by decide +kernel)

lemma pc612 : Nat.primeCounting 612 = 111 :=
  pc_advance 592 20 107 111 pc592 (by decide) (by decide) (by decide +kernel)

lemma pc631 : Nat.primeCounting 631 = 115 :=
  pc_advance 612 19 111 115 pc612 (by decide) (by decide) (by decide +kernel)

lemma pc649 : Nat.primeCounting 649 = 118 :=
  pc_advance 631 18 115 118 pc631 (by decide) (by decide) (by decide +kernel)

lemma pc672 : Nat.primeCounting 672 = 121 :=
  pc_advance 649 23 118 121 pc649 (by decide) (by decide) (by decide +kernel)

lemma pc691 : Nat.primeCounting 691 = 125 :=
  pc_advance 672 19 121 125 pc672 (by decide) (by decide) (by decide +kernel)

lemma pc708 : Nat.primeCounting 708 = 126 :=
  pc_advance 691 17 125 126 pc691 (by decide) (by decide) (by decide +kernel)

lemma pc718 : Nat.primeCounting 718 = 127 :=
  pc_advance 708 10 126 127 pc708 (by decide) (by decide) (by decide +kernel)

lemma pc719 : Nat.primeCounting 719 = 128 :=
  pc_advance 718 1 127 128 pc718 (by decide) (by decide) (by decide +kernel)

lemma pc726 : Nat.primeCounting 726 = 128 :=
  pc_advance 719 7 128 128 pc719 (by decide) (by decide) (by decide +kernel)

lemma pc742 : Nat.primeCounting 742 = 131 :=
  pc_advance 726 16 128 131 pc726 (by decide) (by decide) (by decide +kernel)

lemma pc768 : Nat.primeCounting 768 = 135 :=
  pc_advance 742 26 131 135 pc742 (by decide) (by decide) (by decide +kernel)

lemma pc822 : Nat.primeCounting 822 = 142 :=
  pc_advance 768 54 135 142 pc768 (by decide) (by decide) (by decide +kernel)

lemma pc940 : Nat.primeCounting 940 = 159 :=
  pc_advance 822 118 142 159 pc822 (by decide) (by decide) (by decide +kernel)

lemma pc941 : Nat.primeCounting 941 = 160 :=
  pc_advance 940 1 159 160 pc940 (by decide) (by decide) (by decide +kernel)

lemma pc951 : Nat.primeCounting 951 = 161 :=
  pc_advance 941 10 160 161 pc941 (by decide) (by decide) (by decide +kernel)

lemma pc958 : Nat.primeCounting 958 = 162 :=
  pc_advance 951 7 161 162 pc951 (by decide) (by decide) (by decide +kernel)

lemma pc974 : Nat.primeCounting 974 = 164 :=
  pc_advance 958 16 162 164 pc958 (by decide) (by decide) (by decide +kernel)

lemma pc993 : Nat.primeCounting 993 = 167 :=
  pc_advance 974 19 164 167 pc974 (by decide) (by decide) (by decide +kernel)

lemma pc996 : Nat.primeCounting 996 = 167 :=
  pc_advance 993 3 167 167 pc993 (by decide) (by decide) (by decide +kernel)

lemma pc1011 : Nat.primeCounting 1011 = 169 :=
  pc_advance 996 15 167 169 pc996 (by decide) (by decide) (by decide +kernel)

lemma pc1041 : Nat.primeCounting 1041 = 175 :=
  pc_advance 1011 30 169 175 pc1011 (by decide) (by decide) (by decide +kernel)

lemma pc1082 : Nat.primeCounting 1082 = 180 :=
  pc_advance 1041 41 175 180 pc1041 (by decide) (by decide) (by decide +kernel)

lemma pc1126 : Nat.primeCounting 1126 = 188 :=
  pc_advance 1082 44 180 188 pc1082 (by decide) (by decide) (by decide +kernel)

lemma pc1150 : Nat.primeCounting 1150 = 189 :=
  pc_advance 1126 24 188 189 pc1126 (by decide) (by decide) (by decide +kernel)

lemma pc1186 : Nat.primeCounting 1186 = 194 :=
  pc_advance 1150 36 189 194 pc1150 (by decide) (by decide) (by decide +kernel)

lemma pc1226 : Nat.primeCounting 1226 = 200 :=
  pc_advance 1186 40 194 200 pc1186 (by decide) (by decide) (by decide +kernel)

lemma pc1263 : Nat.primeCounting 1263 = 205 :=
  pc_advance 1226 37 200 205 pc1226 (by decide) (by decide) (by decide +kernel)

lemma pc1299 : Nat.primeCounting 1299 = 211 :=
  pc_advance 1263 36 205 211 pc1263 (by decide) (by decide) (by decide +kernel)

lemma pc1346 : Nat.primeCounting 1346 = 217 :=
  pc_advance 1299 47 211 217 pc1299 (by decide) (by decide) (by decide +kernel)

lemma pc1383 : Nat.primeCounting 1383 = 221 :=
  pc_advance 1346 37 217 221 pc1346 (by decide) (by decide) (by decide +kernel)

lemma pc1418 : Nat.primeCounting 1418 = 223 :=
  pc_advance 1383 35 221 223 pc1383 (by decide) (by decide) (by decide +kernel)

lemma pc1438 : Nat.primeCounting 1438 = 227 :=
  pc_advance 1418 20 223 227 pc1418 (by decide) (by decide) (by decide +kernel)

lemma pc1439 : Nat.primeCounting 1439 = 228 :=
  pc_advance 1438 1 227 228 pc1438 (by decide) (by decide) (by decide +kernel)

lemma pc1454 : Nat.primeCounting 1454 = 231 :=
  pc_advance 1439 15 228 231 pc1439 (by decide) (by decide) (by decide +kernel)

lemma pc1486 : Nat.primeCounting 1486 = 235 :=
  pc_advance 1454 32 231 235 pc1454 (by decide) (by decide) (by decide +kernel)

lemma pc1538 : Nat.primeCounting 1538 = 242 :=
  pc_advance 1486 52 235 242 pc1486 (by decide) (by decide) (by decide +kernel)

lemma pc1542 : Nat.primeCounting 1542 = 242 :=
  pc_advance 1538 4 242 242 pc1538 (by decide) (by decide) (by decide +kernel)

lemma pc1646 : Nat.primeCounting 1646 = 259 :=
  pc_advance 1542 104 242 259 pc1542 (by decide) (by decide) (by decide +kernel)

lemma pc1882 : Nat.primeCounting 1882 = 289 :=
  pc_advance 1646 236 259 289 pc1646 (by decide) (by decide) (by decide +kernel)

lemma pc2138 : Nat.primeCounting 2138 = 322 :=
  pc_advance 1882 256 289 322 pc1882 (by decide) (by decide) (by decide +kernel)

lemma pc2296 : Nat.primeCounting 2296 = 341 :=
  pc_advance 2138 158 322 341 pc2138 (by decide) (by decide) (by decide +kernel)

lemma pc2302 : Nat.primeCounting 2302 = 342 :=
  pc_advance 2296 6 341 342 pc2296 (by decide) (by decide) (by decide +kernel)

lemma pc2558 : Nat.primeCounting 2558 = 375 :=
  pc_advance 2302 256 342 375 pc2302 (by decide) (by decide) (by decide +kernel)

lemma pc2814 : Nat.primeCounting 2814 = 409 :=
  pc_advance 2558 256 375 409 pc2558 (by decide) (by decide) (by decide +kernel)

lemma pc3070 : Nat.primeCounting 3070 = 439 :=
  pc_advance 2814 256 409 439 pc2814 (by decide) (by decide) (by decide +kernel)

lemma pc3086 : Nat.primeCounting 3086 = 441 :=
  pc_advance 3070 16 439 441 pc3070 (by decide) (by decide) (by decide +kernel)

lemma pc3342 : Nat.primeCounting 3342 = 470 :=
  pc_advance 3086 256 441 470 pc3086 (by decide) (by decide) (by decide +kernel)

lemma pc3598 : Nat.primeCounting 3598 = 503 :=
  pc_advance 3342 256 470 503 pc3342 (by decide) (by decide) (by decide +kernel)

lemma pc3738 : Nat.primeCounting 3738 = 521 :=
  pc_advance 3598 140 503 521 pc3598 (by decide) (by decide) (by decide +kernel)

lemma pc3994 : Nat.primeCounting 3994 = 550 :=
  pc_advance 3738 256 521 550 pc3738 (by decide) (by decide) (by decide +kernel)

lemma pc4250 : Nat.primeCounting 4250 = 582 :=
  pc_advance 3994 256 550 582 pc3994 (by decide) (by decide) (by decide +kernel)

lemma pc4506 : Nat.primeCounting 4506 = 610 :=
  pc_advance 4250 256 582 610 pc4250 (by decide) (by decide) (by decide +kernel)

lemma pc4594 : Nat.primeCounting 4594 = 621 :=
  pc_advance 4506 88 610 621 pc4506 (by decide) (by decide) (by decide +kernel)

lemma pc4850 : Nat.primeCounting 4850 = 650 :=
  pc_advance 4594 256 621 650 pc4594 (by decide) (by decide) (by decide +kernel)

lemma pc5106 : Nat.primeCounting 5106 = 682 :=
  pc_advance 4850 256 650 682 pc4850 (by decide) (by decide) (by decide +kernel)

lemma pc5362 : Nat.primeCounting 5362 = 708 :=
  pc_advance 5106 256 682 708 pc5106 (by decide) (by decide) (by decide +kernel)

lemma pc5618 : Nat.primeCounting 5618 = 738 :=
  pc_advance 5362 256 708 738 pc5362 (by decide) (by decide) (by decide +kernel)

lemma pc5874 : Nat.primeCounting 5874 = 773 :=
  pc_advance 5618 256 738 773 pc5618 (by decide) (by decide) (by decide +kernel)

lemma pc6130 : Nat.primeCounting 6130 = 798 :=
  pc_advance 5874 256 773 798 pc5874 (by decide) (by decide) (by decide +kernel)

lemma pc6386 : Nat.primeCounting 6386 = 832 :=
  pc_advance 6130 256 798 832 pc6130 (by decide) (by decide) (by decide +kernel)

lemma pc6552 : Nat.primeCounting 6552 = 846 :=
  pc_advance 6386 166 832 846 pc6386 (by decide) (by decide) (by decide +kernel)

lemma pc6808 : Nat.primeCounting 6808 = 876 :=
  pc_advance 6552 256 846 876 pc6552 (by decide) (by decide) (by decide +kernel)

lemma pc7064 : Nat.primeCounting 7064 = 907 :=
  pc_advance 6808 256 876 907 pc6808 (by decide) (by decide) (by decide +kernel)

lemma pc7320 : Nat.primeCounting 7320 = 932 :=
  pc_advance 7064 256 907 932 pc7064 (by decide) (by decide) (by decide +kernel)

lemma pc7478 : Nat.primeCounting 7478 = 946 :=
  pc_advance 7320 158 932 946 pc7320 (by decide) (by decide) (by decide +kernel)

lemma pc7734 : Nat.primeCounting 7734 = 981 :=
  pc_advance 7478 256 946 981 pc7478 (by decide) (by decide) (by decide +kernel)

lemma pc7990 : Nat.primeCounting 7990 = 1006 :=
  pc_advance 7734 256 981 1006 pc7734 (by decide) (by decide) (by decide +kernel)

lemma pc8191 : Nat.primeCounting 8191 = 1028 :=
  pc_advance 7990 201 1006 1028 pc7990 (by decide) (by decide) (by decide +kernel)

lemma pc8447 : Nat.primeCounting 8447 = 1057 :=
  pc_advance 8191 256 1028 1057 pc8191 (by decide) (by decide) (by decide +kernel)

lemma pc8703 : Nat.primeCounting 8703 = 1084 :=
  pc_advance 8447 256 1057 1084 pc8447 (by decide) (by decide) (by decide +kernel)

lemma pc8959 : Nat.primeCounting 8959 = 1113 :=
  pc_advance 8703 256 1084 1113 pc8703 (by decide) (by decide) (by decide +kernel)

lemma pc9215 : Nat.primeCounting 9215 = 1142 :=
  pc_advance 8959 256 1113 1142 pc8959 (by decide) (by decide) (by decide +kernel)

lemma pc9471 : Nat.primeCounting 9471 = 1173 :=
  pc_advance 9215 256 1142 1173 pc9215 (by decide) (by decide) (by decide +kernel)

lemma pc9727 : Nat.primeCounting 9727 = 1199 :=
  pc_advance 9471 256 1173 1199 pc9471 (by decide) (by decide) (by decide +kernel)

lemma pc9983 : Nat.primeCounting 9983 = 1229 :=
  pc_advance 9727 256 1199 1229 pc9727 (by decide) (by decide) (by decide +kernel)

lemma pc10239 : Nat.primeCounting 10239 = 1254 :=
  pc_advance 9983 256 1229 1254 pc9983 (by decide) (by decide) (by decide +kernel)

lemma pc10495 : Nat.primeCounting 10495 = 1283 :=
  pc_advance 10239 256 1254 1283 pc10239 (by decide) (by decide) (by decide +kernel)

lemma pc10751 : Nat.primeCounting 10751 = 1310 :=
  pc_advance 10495 256 1283 1310 pc10495 (by decide) (by decide) (by decide +kernel)

lemma pc11007 : Nat.primeCounting 11007 = 1336 :=
  pc_advance 10751 256 1310 1336 pc10751 (by decide) (by decide) (by decide +kernel)

lemma pc11263 : Nat.primeCounting 11263 = 1362 :=
  pc_advance 11007 256 1336 1362 pc11007 (by decide) (by decide) (by decide +kernel)

lemma pc11519 : Nat.primeCounting 11519 = 1389 :=
  pc_advance 11263 256 1362 1389 pc11263 (by decide) (by decide) (by decide +kernel)

lemma pc11775 : Nat.primeCounting 11775 = 1409 :=
  pc_advance 11519 256 1389 1409 pc11519 (by decide) (by decide) (by decide +kernel)

lemma pc12031 : Nat.primeCounting 12031 = 1440 :=
  pc_advance 11775 256 1409 1440 pc11775 (by decide) (by decide) (by decide +kernel)

lemma pc12287 : Nat.primeCounting 12287 = 1469 :=
  pc_advance 12031 256 1440 1469 pc12031 (by decide) (by decide) (by decide +kernel)

lemma pc12543 : Nat.primeCounting 12543 = 1498 :=
  pc_advance 12287 256 1469 1498 pc12287 (by decide) (by decide) (by decide +kernel)

lemma pc12799 : Nat.primeCounting 12799 = 1526 :=
  pc_advance 12543 256 1498 1526 pc12543 (by decide) (by decide) (by decide +kernel)

lemma pc13055 : Nat.primeCounting 13055 = 1555 :=
  pc_advance 12799 256 1526 1555 pc12799 (by decide) (by decide) (by decide +kernel)

lemma pc13106 : Nat.primeCounting 13106 = 1559 :=
  pc_advance 13055 51 1555 1559 pc13055 (by decide) (by decide) (by decide +kernel)

lemma pc13362 : Nat.primeCounting 13362 = 1585 :=
  pc_advance 13106 256 1559 1585 pc13106 (by decide) (by decide) (by decide +kernel)

lemma pc13618 : Nat.primeCounting 13618 = 1609 :=
  pc_advance 13362 256 1585 1609 pc13362 (by decide) (by decide) (by decide +kernel)

lemma pc13874 : Nat.primeCounting 13874 = 1638 :=
  pc_advance 13618 256 1609 1638 pc13618 (by decide) (by decide) (by decide +kernel)

lemma pc14130 : Nat.primeCounting 14130 = 1663 :=
  pc_advance 13874 256 1638 1663 pc13874 (by decide) (by decide) (by decide +kernel)

lemma pc14386 : Nat.primeCounting 14386 = 1684 :=
  pc_advance 14130 256 1663 1684 pc14130 (by decide) (by decide) (by decide +kernel)

lemma pc14642 : Nat.primeCounting 14642 = 1715 :=
  pc_advance 14386 256 1684 1715 pc14386 (by decide) (by decide) (by decide +kernel)

lemma pc14898 : Nat.primeCounting 14898 = 1746 :=
  pc_advance 14642 256 1715 1746 pc14642 (by decide) (by decide) (by decide +kernel)

lemma pc15154 : Nat.primeCounting 15154 = 1770 :=
  pc_advance 14898 256 1746 1770 pc14898 (by decide) (by decide) (by decide +kernel)

lemma pc15410 : Nat.primeCounting 15410 = 1800 :=
  pc_advance 15154 256 1770 1800 pc15154 (by decide) (by decide) (by decide +kernel)

lemma pc15666 : Nat.primeCounting 15666 = 1827 :=
  pc_advance 15410 256 1800 1827 pc15410 (by decide) (by decide) (by decide +kernel)

lemma pc15922 : Nat.primeCounting 15922 = 1856 :=
  pc_advance 15666 256 1827 1856 pc15666 (by decide) (by decide) (by decide +kernel)

lemma pc16178 : Nat.primeCounting 16178 = 1879 :=
  pc_advance 15922 256 1856 1879 pc15922 (by decide) (by decide) (by decide +kernel)

lemma pc16384 : Nat.primeCounting 16384 = 1900 :=
  pc_advance 16178 206 1879 1900 pc16178 (by decide) (by decide) (by decide +kernel)

end E137Proof.FiniteTest

#print axioms E137Proof.FiniteTest.pc16384
