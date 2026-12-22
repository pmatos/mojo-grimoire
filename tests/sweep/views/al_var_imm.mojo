def f(mut a: List[Int], b: Span[mut=False, Int, _]):
    a.append(9)
    print(b)

def main():
    var xs: List[Int] = [1, 2, 3]
    var v = xs[0:]
    f(xs, v)
