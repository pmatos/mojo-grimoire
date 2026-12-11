def g(var a: List[Int], b: List[Int]) -> ref [a] List[Int]:
    return a


def main():
    var xs: List[Int] = [1, 2]
    ref r = g(xs^, xs)
    print(1)
