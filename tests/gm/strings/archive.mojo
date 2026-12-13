def is_archive(path: String) -> Bool:
    return path.startswith("data/") and path.endswith(".csv")


def main():
    var directory = String("data/")
    var report = directory + "sales.csv"
    print(is_archive(report))
    print(is_archive("tmp/sales.csv"))
    print(is_archive(directory + "sales.tsv"))
