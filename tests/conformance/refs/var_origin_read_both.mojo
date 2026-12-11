def f(var a: List[Int]) -> ref [a] List[Int]:
    return a


def main():
    var xs: List[Int] = [1, 2]
    ref r = f(xs^)
    xs = [7]
    print(len(r))
    print(len(xs))
