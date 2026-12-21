def f(n: Int) -> Tuple[Optional[Int], Bool]:
    if n > 0:
        return (n, True)
    return (None, False)


def main():
    var o, ok = f(3)
    print(o, ok)
    o, ok = f(0)
    print(o, ok)
