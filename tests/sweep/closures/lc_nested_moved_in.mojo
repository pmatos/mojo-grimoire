def main():
    var xs = [1, 2]
    var ys = [[x * y for y in xs] for x in xs]
    def f() {var ys^} -> Int:
        return [row[1] for row in ys][1]
    print(f())
