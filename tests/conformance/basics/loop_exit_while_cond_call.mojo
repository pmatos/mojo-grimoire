def more(n: Int) -> Bool:
    print("test", n)
    return n < 4

def main():
    var n = 0
    while more(n):
        n += 1
        if n == 2:
            continue
        if n == 3:
            break
        print("body", n)
    print("after", n)
