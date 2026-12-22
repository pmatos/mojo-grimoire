def qs(s: Span[mut=True, Int, _]):
    if len(s) < 2:
        return
    var p = s[0]
    var j = 0
    for i in range(1, len(s)):
        if s[i] < p:
            j += 1
            var t = s[i]
            s[i] = s[j]
            s[j] = t
    var t = s[0]
    s[0] = s[j]
    s[j] = t
    qs(s[0:j])
    qs(s[j + 1:])

def main():
    var xs: List[Int] = [5, 3, 8, 1, 9, 2]
    qs(xs)
    print(xs)
