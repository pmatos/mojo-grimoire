def f(mut o: Optional[Int]):
    o = 9


def main():
    var o: Optional[Int] = 1
    ref r = o.value()
    f(o)
    print(r)
