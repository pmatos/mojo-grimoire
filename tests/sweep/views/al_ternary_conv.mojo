def f(mut a: List[Int], b: Span[Int, _]):
    a.append(9)
    print(b)

def main():
    var xs: List[Int] = [1, 2, 3]
    var ys: List[Int] = [1, 2, 3]
    f(xs, xs if len(xs) == 3 else ys)
