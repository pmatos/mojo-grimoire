def main():
    var a = [1, 2, 3]
    var b = [True, True]
    var c = [[1, 2], [3, 4]]
    var xs: List[Int] = [5]
    var ys: List[Int] = [6, 7]
    var d = [xs.copy(), ys.copy()]
    print(a.__contains__(2), a.__contains__(5), b.__contains__(False))
    print(c.__contains__([3, 4]), c.__contains__([4, 3]), d.__contains__(ys))
    print(a.__contains__([3]), c[1].__contains__(4))
