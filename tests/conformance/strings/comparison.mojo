def main():
    var x = String(11)
    var y = String(9)
    print(x < y, x > y, x <= y, x >= y, x != y, x == y)
    print(String() or x, x and y, not String())
    if x:
        x += x.copy()
    print(x.startswith(y), x.endswith(String(11)), x.startswith(String(11), 2))
