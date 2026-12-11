def f(var a: List[Int], b: List[Int]) -> ref [a, b] List[Int]:
    return b


def main():
    var xs: List[Int] = [1]
    var ys: List[Int] = [1, 2]
    ref r = f(xs^, ys)
    print(len(ys))
