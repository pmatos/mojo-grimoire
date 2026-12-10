def side(n: Int) -> Int:
    print("side", n)
    return n


def main():
    var x: Int = 1
    var l: List[Int] = [1, 2, 3]
    _: Int = 3
    _: Int = x
    _: Bool = x == 1
    _: List[Int] = l
    _: List[Int] = [4, 5]
    _: Int = side(1) + side(2)
    var _: Int = side(3)
    x = 2
    print(x, len(l))
