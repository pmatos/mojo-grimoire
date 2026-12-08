def main():
    var xs: List[Int] = [1, 2]
    var ys: List[Int] = [1, 3]
    print(xs.__eq__(ys), xs.__ne__(ys), xs.__eq__(xs))
    print(xs.__eq__([1, 2]), xs.__ne__([1, 3]), len(xs))
    var bs: List[Bool] = [True]
    var cs: List[Bool] = [False]
    print(bs.__eq__(cs), bs.__ne__(cs))
    var xss: List[List[Int]] = [List[Int]()]
    var yss: List[List[Int]] = [List[Int]()]
    print(xss.__eq__(yss), xss.__ne__(yss))
