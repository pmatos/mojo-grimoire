def f(a: Int, b: Int):
    print(a, b)

def main():
    var xs: List[Int] = [1, 2, 3]
    f(len(xs[0:1]), len(xs[1:]))
