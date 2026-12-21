def main():
    var t = (1, 2)
    ref r = t[0]
    t[1] = 5
    print(r, t)
