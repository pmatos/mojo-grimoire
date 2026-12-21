def inc(mut n: Int):
    n += 1


def main():
    var o: Optional[Int] = 3
    inc(o.value())
    print(o)
