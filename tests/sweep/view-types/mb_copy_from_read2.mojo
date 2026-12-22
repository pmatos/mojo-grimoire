def f(s: Span[Int, _]):
    s.copy_from([1])

def main():
    f([2])
