def two(mut a: Int, b: Int):
    a += b


def main():
    var o: Optional[Int] = 1
    var p: Optional[Int] = 5
    two(o.value(), p.value())
    print(o)
