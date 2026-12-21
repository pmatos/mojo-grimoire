def two(mut a: Int, o: Optional[Int]):
    a = 7
    print(o)


def main():
    var o: Optional[Int] = 1
    two(o.value(), o)
