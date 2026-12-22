def sub(s: Span[Int, _]) -> Span[Int, s.origin]:
    return s[1:]

def f(mut a: List[Int], b: Span[mut=False, Int, _]):
    a.append(9)
    print(b)

def main():
    var xs: List[Int] = [1, 2, 3]
    f(xs, sub(xs))
