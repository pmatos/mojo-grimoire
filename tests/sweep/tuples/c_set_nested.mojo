def main():
    var a = 0
    var b = 0
    var c = 0
    a, (b, c) = (1, (2, 3))
    print(a, b, c)
