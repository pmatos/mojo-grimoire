def f(mut t: Tuple[Int, Bool]):
    t[0] = 7


def main():
    var t = (1, True)
    f(t)
    print(t)
