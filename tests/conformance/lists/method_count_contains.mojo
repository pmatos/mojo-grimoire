def main():
    var xs: List[Int] = [4, 2, 4]
    print(xs.count(4), xs.count(2 * 2), xs.count(9), xs.__contains__(2), xs.__contains__(-2 + 3))
    var bs: List[Bool] = [True, False, True]
    print(bs.count(True), bs.__contains__(1 == 2))
    var ls: List[List[Int]] = [[1], [2, 3], []]
    var ys: List[Int] = [2, 3]
    print(ls.count(ys), ls.__contains__([]), ls.count([1, 2]), len(ys))
    print(ls.count(ls[0]))
