def f(s: Span[Int, _]):
    print(s)

def main():
    f([1, 2][1:])
    f([True])
