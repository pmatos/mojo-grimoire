comptime N = 3
def main():
    var ys = [N * 2 for N in range(3)]
    for y in ys:
        print(y)
    print(N)
