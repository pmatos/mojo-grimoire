@fieldwise_init
struct S:
    var t: Tuple[Optional[Int], Int]


def main():
    var s = S((1, 2))
    print(s.t)
