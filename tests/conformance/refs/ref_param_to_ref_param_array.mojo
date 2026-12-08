def g(ref x: Array[Int, 1]) -> Int: return x[0]
def f(ref w: Array[Int, 1]):
    ref r = w[0]
    var n = g(w)
    print(r, n)
def main():
    var w: Array[Int, 1] = [1]
    f(w)
