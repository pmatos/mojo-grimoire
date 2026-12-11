def f(var a: List[Int]) -> ref [a] List[Int]:
    return a


def main():
    var xs: List[Int] = [1, 2]
    ref r = f(xs^)
    if len(r) > 0:
        print(1)
