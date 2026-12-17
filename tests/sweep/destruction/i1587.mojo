def main():
    var p: P        # two Int fields, x and y
    p.x = 1         # the fixed compiler rejects the program here
    p.y = 2
    print(p.x, p.y)
