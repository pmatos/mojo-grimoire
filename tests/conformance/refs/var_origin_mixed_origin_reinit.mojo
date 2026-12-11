def f(var a: List[Int], b: List[Int]) -> ref [a, b] List[Int]:
    return b


def main():
    var xs: List[Int] = [1, 2]
    var ys: List[Int] = [3]
    ref r = f(xs^, ys)
    xs = [5, 6]
    print(len(r))
