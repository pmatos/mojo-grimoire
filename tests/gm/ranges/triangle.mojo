def main():
    var rows = 4
    var cells = 0
    for row in range(1, rows + 1):
        var total = 0
        for column in range(1, row + 1):
            total += row * column
            cells += 1
        print(row, total)
    print("cells", cells)
