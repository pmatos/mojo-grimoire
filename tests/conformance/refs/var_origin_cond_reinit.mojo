def f(var a: List[Int]) -> ref [a] List[Int]:
    return a


def main():
    var xs: List[Int] = [1, 2]
    ref r = f(xs^)
    var c = len(xs) > 0
    if c:
        xs = [7, 8, 9]
    print(len(r))
