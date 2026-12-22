def f(mut xs: Array[Int, 3]):
    xs[1:][0] = 9

def main():
    var xs: Array[Int, 3] = [1, 2, 3]
    f(xs)
    print(xs)
