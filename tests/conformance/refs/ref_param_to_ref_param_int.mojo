def g(ref x: Int) -> Int: return x
def f(ref w: Int):
    ref r = w
    var n = g(w)
    print(r, n)
def main():
    var w: Int = 1
    f(w)
