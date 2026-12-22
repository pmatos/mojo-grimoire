def g(mut l: Array[Int, 3]):
    l[1] = 7

def main():
    var xs: Array[Int, 3] = [1, 2, 3]
    var a = xs[1:]
    g(xs)
    print(a)
