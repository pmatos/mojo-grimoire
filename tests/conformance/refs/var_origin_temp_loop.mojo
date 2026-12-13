def f(var a: List[Int]) -> ref [a] List[Int]:
    return a


def main():
    var n = 0
    while n < 2:
        ref r = f([n])
        n += 1
    print(n)
