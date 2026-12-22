def main():
    var i = 0
    var best = (0, 0)
    while i < 4:
        if (i * i % 3, i) > best:
            best = (i * i % 3, i)
        i += 1
    print(best)
