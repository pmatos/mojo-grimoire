def inc(mut n: Int):
    n += 10


def f(xs: List[Int]):
    inc(xs[1:][0])

def main():
    f([1, 2])
