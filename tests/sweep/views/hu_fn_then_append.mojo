def f(s: Span[Int, _]) -> Span[Int, s.origin]:
    return s[1:]

def main():
    var xs: List[Int] = [1, 2, 3]
    var a = f(xs)
    xs.append(4)
    print(a)
