def f(var l: List[Int], s: Span[Int, _]):
    l.append(1)
    print(l, s)

def main():
    var xs: List[Int] = [1, 2, 3]
    var a = xs[0:]
    f(xs.copy(), a)
