def two(mut a: Int, b: Int):
    a += b


def main():
    var o: Optional[Int] = 1
    two(o.value(), o.value())
    print(o)
