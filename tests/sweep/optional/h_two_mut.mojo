def two(mut a: Int, mut b: Int):
    a = 1
    b = 2


def main():
    var o: Optional[Int] = 1
    two(o.value(), o.value())
    print(o)
