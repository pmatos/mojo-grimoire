def f(mut n: Int, k: Int):
    n += k

def main():
    var xs: List[Int] = [1, 2, 3]
    var a = xs[0:]
    f(a[0], len(xs))
    f(a[0], a[1])
    f(xs[0], a[1])
    print(xs)
