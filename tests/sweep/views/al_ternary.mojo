def f(mut a: List[Int], b: Span[Int, _]):
    a.append(9)
    print(b)

def main():
    var xs: List[Int] = [1, 2, 3]
    f(xs, xs[0:] if len(xs) == 3 else xs[1:])
