def two(a: Int, mut o: Optional[Int]):
    o = None
    print(a, o)


def main():
    var o: Optional[Int] = 1
    two(o.value(), o)
