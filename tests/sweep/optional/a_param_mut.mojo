def f(mut o: Optional[Int]):
    o = 5


def main():
    var o: Optional[Int] = None
    f(o)
    print(o)
